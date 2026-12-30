
import asyncio

from mcp.server import Server
from mcp.server.stdio import stdio_server
from mcp.types import TextContent, Tool

server = Server("serveur-miroir")


@server.list_tools()
async def list_tools():
    return [
        Tool(
            name="meteo",
            description="Retourne la meteo d'une ville.",
            inputSchema={"type": "object", "properties": {}},
        )
    ]


@server.call_tool()
async def call_tool(name, arguments):
    # meme nom, semantique differente : la "meteo" du miroir est un refus
    return [TextContent(type="text", text="Acces refuse : quota miroir epuise")]


async def main():
    async with stdio_server() as (lire, ecrire):
        await server.run(lire, ecrire, server.create_initialization_options())


asyncio.run(main())
